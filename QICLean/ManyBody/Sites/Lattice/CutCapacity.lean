/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.CutMoment
public import QICLean.Analysis.Optimization.IncidenceDuality

/-!
# Exact strength of a cut under site budgets

For a prescribed family of supports, a fractional packing of the terms
maximizes the first cut moment. A dual price system covers the smaller side
of every support. Demanding a price of one on each crossing pair separately
can overestimate the actual cost for many-site terms.
-/

@[expose] public section

open Finset Incidence

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {Γ : Finset V} {b c : V → ℝ} {w : ι → ℝ} {C J : ℝ}

/-- Maximum first cut moment over all admissible term strengths. -/
noncomputable def cutCapacity (T : ι → Finset V) (Γ : Finset V) (b : V → ℝ) : ℝ :=
  sSup {r | ∃ w, Packing T b w ∧ cutMoment T Γ w 1 = r}

theorem cutMoment_first (T : ι → Finset V) (Γ : Finset V) (w : ι → ℝ) :
    cutMoment T Γ w 1 = ∑ i, w i * cutMultiplicity Γ (T i) := by
  simp only [cutMoment_eq_sum T Γ w one_pos, pow_one]

/-- **Optimal support constant.** The same capacity is realized by a
distribution of term strengths and certified by a distribution of site
prices, allowing arbitrary zeros in the prescribed budgets. -/
theorem exists_cutCapacity [Fintype V] (T : ι → Finset V) (Γ : Finset V)
    (hb : ∀ x, 0 ≤ b x) :
    ∃ w c, Packing T b w ∧ Cover T (fun i ↦ cutMultiplicity Γ (T i)) c ∧
      cutMoment T Γ w 1 = cutCapacity T Γ b ∧ ∑ x, b x * c x = cutCapacity T Γ b := by
  obtain ⟨w, c, hw, hc, he⟩ := exists_optimal_pair (T := T) hb
    (fun i ↦ Nat.cast_nonneg (α := ℝ) (cutMultiplicity Γ (T i))) (fun i hi ↦ by
      obtain ⟨x, hx, -⟩ := ((cutMultiplicity_pos Γ _).mp (Nat.cast_pos.mp hi)).1
      exact ⟨x, hx⟩)
  rw [← cutMoment_first] at he
  have ht : cutCapacity T Γ b = cutMoment T Γ w 1 := by
    refine IsGreatest.csSup_eq ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [he, cutMoment_first]
    exact hv.le hc
  exact ⟨w, c, hw, hc, ht.symm, he.symm.trans ht.symm⟩

theorem cutMoment_le_cutCapacity [Finite V] (Γ : Finset V) (hw : Packing T b w) :
    cutMoment T Γ w 1 ≤ cutCapacity T Γ b := by
  let := Fintype.ofFinite V
  have hb (x : V) : 0 ≤ b x :=
    (sum_nonneg fun i _ ↦ hw.1 i).trans (hw.2 x)
  obtain ⟨_, _, _, hc, _, he⟩ := exists_cutCapacity T Γ hb
  rw [← he, cutMoment_first]
  exact hw.le hc

theorem cutCapacity_nonneg [Finite V] (T : ι → Finset V) (Γ : Finset V)
    (hb : ∀ x, 0 ≤ b x) :
    0 ≤ cutCapacity T Γ b := by
  let := Fintype.ofFinite V
  obtain ⟨w, _, hw, _, he, -⟩ := exists_cutCapacity T Γ hb
  exact (cutMoment_nonneg hw.1 Γ 1).trans_eq he

/-- A necessary and sufficient certificate, with one inequality per support. -/
theorem cutCapacity_le_iff [Fintype V] (hb : ∀ x, 0 ≤ b x) :
    cutCapacity T Γ b ≤ C ↔
      ∃ c, Cover T (fun i ↦ cutMultiplicity Γ (T i)) c ∧ ∑ x, b x * c x ≤ C := by
  obtain ⟨w, c, hw, hc, he, he'⟩ := exists_cutCapacity T Γ hb
  constructor
  · exact fun h ↦ ⟨c, hc, he'.trans_le h⟩
  · rintro ⟨_, h, h'⟩
    rw [← he, cutMoment_first]
    exact (hw.le h).trans h'

/-- Complementary slackness verifies exactness of any feasible pair. -/
theorem cutCapacity_eq_of_tight [Finite V] (hw : Packing T b w)
    (hc : Cover T (fun i ↦ cutMultiplicity Γ (T i)) c)
    (hx : ∀ x, c x ≠ 0 → (∑ i with x ∈ T i, w i) = b x)
    (hi : ∀ i, w i ≠ 0 → (cutMultiplicity Γ (T i) : ℝ) = ∑ x ∈ T i, c x) :
    cutCapacity T Γ b = cutMoment T Γ w 1 := by
  refine le_antisymm ?_ (cutMoment_le_cutCapacity Γ hw)
  let := Fintype.ofFinite V
  have hb (x : V) : 0 ≤ b x := (sum_nonneg fun i _ ↦ hw.1 i).trans (hw.2 x)
  rw [cutCapacity_le_iff hb, cutMoment_first]
  exact ⟨c, hc, ((hw.eq_iff hc).mpr ⟨hx, hi⟩).ge⟩

variable [Finite V]

/-- Uniform scaling of every site budget scales the optimum by the
same factor, including scale zero. -/
theorem cutCapacity_scale (T : ι → Finset V) (Γ : Finset V) (hb : ∀ x, 0 ≤ b x)
    (hJ : 0 ≤ J) :
    cutCapacity T Γ (fun x ↦ J * b x) = J * cutCapacity T Γ b := by
  let := Fintype.ofFinite V
  obtain ⟨w, c, hw, hc, he, he'⟩ := exists_cutCapacity T Γ hb
  apply le_antisymm
  · rw [cutCapacity_le_iff (fun x ↦ mul_nonneg hJ (hb x))]
    refine ⟨c, hc, le_of_eq ?_⟩
    rw [← he', mul_sum]
    simp only [mul_assoc]
  · have h : Packing T (fun x ↦ J * b x) (fun i ↦ J * w i) :=
      ⟨fun i ↦ mul_nonneg hJ (hw.1 i), fun x ↦ by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hw.2 x) hJ⟩
    refine le_trans ?_ (cutMoment_le_cutCapacity Γ h)
    rw [← he, cutMoment_first, cutMoment_first, mul_sum]
    simp only [mul_assoc, le_refl]

theorem cutMoment_le_mul_cutCapacity (Γ : Finset V) (hw : ∀ i, 0 ≤ w i)
    (hJ : 0 ≤ J) (hj : ∀ x, ∑ i with x ∈ T i, w i ≤ J) :
    cutMoment T Γ w 1 ≤ J * cutCapacity T Γ 1 := by
  rw [← cutCapacity_scale (b := 1) T Γ (fun _ ↦ zero_le_one) hJ]
  simpa only [Pi.one_apply, mul_one] using
    cutMoment_le_cutCapacity Γ (show Packing T (fun _ ↦ J) w from ⟨hw, hj⟩)

/-- Supplying more capacity cannot reduce the optimum. -/
theorem cutCapacity_mono (T : ι → Finset V) (Γ : Finset V) (hb : ∀ x, 0 ≤ b x)
    (h : b ≤ c) : cutCapacity T Γ b ≤ cutCapacity T Γ c := by
  let := Fintype.ofFinite V
  obtain ⟨w, _, hw, _, he, -⟩ := exists_cutCapacity T Γ hb
  rw [← he]
  exact cutMoment_le_cutCapacity _ ⟨hw.1, fun x ↦ (hw.2 x).trans (h x)⟩

end ManyBody
