/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Balanced
public import QICLean.Kraus.Wielandt.ExactLength.PencilTraces
import QICLean.Kraus.Wielandt.ExactLength.Matrix
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Sharp vector spread over the complex numbers

If some positive power fills the endomorphism algebra, the words of length
`n² - n + 1` send each nonzero vector onto a spanning family. This concerns
the action on one input at a time. Injectivity of the entire word span is
a separate, stronger property.

A missing output forces bounded normalized traces along every pencil in the
letter space. Infinitely many letters along the pencil are then isospectral
up to scale. Two of them must act identically on some word space, contradicting
the choice of a pencil that moves every word space up to the target length.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {S : Submodule ℂ (End ℂ V)} {A B : End ℂ V} {N k : ℕ} {x : V}

private theorem exists_moving_direction (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hproper : S ^ k ≠ ⊤) :
    ∃ B ∈ S, ∀ j : ℕ, 0 < j → j ≤ k →
      ¬ ∀ X ∈ S ^ j, B * X ∈ (S ^ j).map (mulLeft ℂ A) := by
  let T (j : Fin k) := ⨅ X : ↥(S ^ (j.val + 1)),
    ((S ^ (j.val + 1)).map (mulLeft ℂ A)).comap ((mulRight ℂ X.val).comp S.subtype)
  have ht (j : Fin k) : T j ≠ ⊤ := by
    intro he
    have hle : S ^ (j.val + 1 + 1) ≤ (S ^ (j.val + 1)).map (mulLeft ℂ A) := by
      rw [pow_succ' S (j.val + 1)]
      apply Submodule.mul_le.mpr
      intro B hB X hX
      have hm : (⟨B, hB⟩ : S) ∈ T j := he.ge Submodule.mem_top
      exact ((Submodule.mem_iInf _).mp hm) ⟨X, hX⟩
    have hne : S ^ (j.val + 1) ≠ ⊤ := fun h ↦
      hproper (submodule_pow_eq_top_of_le (Nat.succ_pos _) h j.isLt)
    exact not_lt_of_ge ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _))
      (finrank_pow_lt_of_isUnit hA hu hN hfull hne)
  obtain ⟨B, hB⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T ht
  refine ⟨B.val, B.property, ?_⟩
  rintro (_ | j) hj hjk h
  · omega
  apply hB ⟨j, hjk⟩
  exact (Submodule.mem_iInf _).mpr fun X ↦ h X.val X.property

private theorem infinite_spectrum_of_missing (hA : A ∈ S) (hu : IsUnit A) (hB : B ∈ S)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank ℂ V ^ 2 - finrank ℂ V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    ∃ p : Polynomial ℂ, {z : ℂ | ∃ c : ℂ, c ≠ 0 ∧ IsUnit (c • (A + z • B)) ∧
      (c • (A + z • B)).charpoly = p}.Infinite := by
  let : Nontrivial V := ⟨x, 0, hx⟩
  let : NeZero (finrank ℂ V) := ⟨finrank_pos.ne'⟩
  let b := finBasis ℂ V
  let e := toMatrixAlgEquiv b
  have hie (T : End ℂ V) (ht : IsUnit (e T)) : IsUnit T := by
    simpa only [AlgEquiv.symm_apply_apply] using (ht.map e.symm)
  obtain ⟨p, hp⟩ := infinite_charpoly_fiber_of_trace_bound (e A) (e B) (hu.map e)
    (C₀ := (finrank ℂ V : ℝ) ^ finrank ℂ V) (by
      intro z hz i
      rw [← map_smul, ← map_add] at hz ⊢
      have h := trace_pow_bound_of_missing (A := (hie _ hz).unit)
        (S.add_mem hA (S.smul_mem z hB)) hN hfull hx hk hbad i
      rw [trace_eq_matrix_trace ℂ b, ← det_toMatrix b] at h
      rw [← map_pow, Fintype.card_fin]
      exact h)
  refine ⟨p, hp.mono ?_⟩
  rintro z ⟨c, hc, hz, he⟩
  rw [← map_smul, ← map_add] at hz
  have hunit : IsUnit (c • (A + z • B)) := (hie _ hz).smul (Units.mk0 c hc)
  refine ⟨c, hc, hunit, ?_⟩
  rw [← map_smul e z, ← map_add, ← map_smul] at he
  exact (charpoly_toMatrix _ b).symm.trans he

private theorem pencil_multiples {W : Submodule ℂ (End ℂ V)} {C : End ℂ V}
    (hu : IsUnit A) {s t : ℂ} (hne : s ≠ t)
    (hs : ∀ X ∈ W, (A + s • B) * X ∈ W.map (mulRight ℂ C))
    (ht : ∀ X ∈ W, (A + t • B) * X ∈ W.map (mulRight ℂ C)) :
    ∀ X ∈ W, B * X ∈ W.map (mulLeft ℂ A) := by
  let U := W.map (mulRight ℂ C)
  have hb (X) (hX : X ∈ W) : B * X ∈ U := by
    apply (U.smul_mem_iff (sub_ne_zero.mpr hne)).mp
    have h := U.sub_mem (hs X hX) (ht X hX)
    rwa [add_mul, add_mul, add_sub_add_left_eq_sub, ← sub_mul, ← sub_smul, smul_mul_assoc] at h
  have hle : W.map (mulLeft ℂ A) ≤ U := by
    rintro _ ⟨X, hX, rfl⟩
    have h := U.sub_mem (hs X hX) (U.smul_mem s (hb X hX))
    rwa [add_mul, smul_mul_assoc, add_sub_cancel_right] at h
  have he : W.map (mulLeft ℂ A) = U := by
    apply Submodule.eq_of_le_of_finrank_le hle
    refine (Submodule.finrank_map_le _ _).trans ?_
    rw [← range_domRestrict, finrank_range_of_inj]
    exact fun _ _ h ↦ Subtype.ext ((IsUnit.isUnit_iff_mulLeft_bijective.mp hu).1 h)
  exact fun X hX ↦ he.ge (hb X hX)

/-- The sharp bound on spreading each input separately. The hypothesis only asks
that the linear span of the words be the whole algebra at one positive length.
The invertible case uses compactness and polynomial pencils over the complex numbers. -/
theorem exists_pow_apply_eq_of_sharp (S : Submodule ℂ (End ℂ V))
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank ℂ V ^ 2 - finrank ℂ V + 1 ≤ k)
    (hx : x ≠ 0) : ∀ y : V, ∃ T ∈ S ^ k, T x = y := by
  by_contra hbad
  have hproper : S ^ k ≠ ⊤ := by
    intro he
    apply hbad
    intro y
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one ℂ hx
    exact ⟨φ.smulRight y, by rw [he]; exact Submodule.mem_top, by simp [hφ]⟩
  obtain ⟨A, hA, hu⟩ : ∃ A ∈ S, IsUnit A := by
    by_contra! hsing
    by_cases hn : 2 ≤ finrank ℂ V
    · exact hproper (endSubmodule_pow_eq_top_of_singular S hn hN hfull hsing hk)
    · exact hproper (endSubmodule_pow_eq_top_of_sq_sub_one S hN hfull (by omega))
  obtain ⟨B, hB, hmove⟩ := exists_moving_direction hA hu hN hfull hproper
  obtain ⟨p, hp⟩ := infinite_spectrum_of_missing hA hu hB hN hfull hx hk hbad
  let T := {z : ℂ | ∃ c : ℂ, c ≠ 0 ∧ IsUnit (c • (A + z • B)) ∧
    (c • (A + z • B)).charpoly = p}
  let : Infinite T := hp.to_subtype
  obtain ⟨w, hwS, hw, hwp⟩ := (show ∃ C ∈ S, IsUnit C ∧ C.charpoly = p by
    obtain ⟨z, c, _, hz, he⟩ := hp.nonempty
    exact ⟨_, S.smul_mem c (S.add_mem hA (S.smul_mem z hB)), hz, he⟩)
  have hstep (z : T) : ∃ j : Fin (k + 1), 0 < j.val ∧
      ∀ X ∈ S ^ j.val, (A + z.val • B) * X ∈ (S ^ j.val).map (mulRight ℂ w) := by
    obtain ⟨c, hc, _, he⟩ := z.property
    obtain ⟨j, hj, hjk, hf⟩ := exists_pow_translate_of_charpoly_eq
      (A := w) (B := c • (A + z.val • B)) hwS hw
      (S.smul_mem _ (S.add_mem hA (S.smul_mem _ hB))) (hwp.trans he.symm) hN hfull hx hk hbad
    refine ⟨⟨j, Nat.lt_succ_of_le hjk⟩, hj, ?_⟩
    intro X hX
    exact (Submodule.smul_mem_iff _ hc).mp (by rw [← smul_mul_assoc]; exact hf _ hX)
  choose f hf using hstep
  obtain ⟨s, t, hst, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hs := hf s
  rw [he] at hs
  exact hmove (f t).val hs.1 (Nat.le_of_lt_succ (f t).isLt)
    (pencil_multiples hu (fun h ↦ hst (Subtype.ext h)) hs.2 (hf t).2)

end Wielandt
