/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.PairedAreaLaw
import QICLean.Analysis.Real.Tanh

/-!
# Conditional information with an intermediate separator

Choose any cut separating the two ends. Separator sites inside
the conditioning region cost only half the symmetric price.
The other separator sites use the adaptive two-cut bound.
-/

@[expose] public section

open scoped symmDiff Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace Interaction.IsCouplingWeight

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH

variable {A B C D U : Finset V} (hp : IsTripartition A B C)
    (ha : A ⊆ D) (hc : C ⊆ Dᶜ)
    (hs : ∀ i, S i ⊆ D \ U ∪ U ∨ S i ⊆ U ∪ (Dᶜ \ U))

include hp ha hc hs

include hρ ht in
/-- **Conditional area law at any intermediate cut.** Moving sites
inside the conditioning region costs no single-site information. -/
theorem mixedCMI_le_bufferArea {b : V → ℝ}
    (hb : ∀ x ∈ U, |β| * siteCoupling S w x ≤ b x) :
    mixedCMI ρ hρ.isHermitian A B C ≤ E +
      ∑ x ∈ U, if x ∈ B then b x * Real.thermalResponse (b x) E / 2
        else Real.robustArea (b x) E := by
  let t (x : V) := |β| * siteCoupling S w x
  let f (x : V) := if x ∈ B then 0 else stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ
  refine (hw.le_adaptive_of_move hH β hρ ht (b := t) (fun _ ↦ le_rfl) hs f
    (fun T _ ↦ mixedCMI_le_symmDiff hρ ht hp ha hc T)).trans
    (add_le_add le_rfl (sum_le_sum fun x hx ↦ ?_))
  have hn : 0 ≤ t x := mul_nonneg (abs_nonneg _) (siteCoupling_nonneg S w hw.nonneg x)
  by_cases h : x ∈ B
  · rw [ite_eq_left h, show f x = 0 by simp [f, h], zero_add]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul (hb x hx) (Real.thermalResponse_mono hn (hb x hx) E)
        (Real.thermalResponse_nonneg hn E) (hn.trans (hb x hx))) zero_le_two)
  rw [ite_eq_right h, show f x = _ from ite_eq_right h]
  refine le_trans ?_ (Real.robustArea_mono hn (hb x hx) E)
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (add_le_add (hw.single_site_information_le hH β hρ ht x) le_rfl) zero_le_two)

/-- At equilibrium each conditioning site has price `t tanh(t/2)`. -/
theorem mixedCMI_gibbsState_le_bufferArea {b : V → ℝ}
    (hb : ∀ x ∈ U, |β| * siteCoupling S w x ≤ b x) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      ∑ x ∈ U, if x ∈ B then b x * Real.tanh (b x / 2) else Real.pairedArea (b x) := by
  have h := hw.mixedCMI_le_bufferArea hH β (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) hp ha hc hs hb
  simp only [quantumRelativeEntropy_self, zero_add, Real.thermalResponse_zero] at h
  refine h.trans_eq (sum_congr rfl fun x hx ↦ ?_)
  have hn := (mul_nonneg (abs_nonneg β) (siteCoupling_nonneg S w hw.nonneg x)).trans (hb x hx)
  rw [Real.robustArea_zero hn]
  split <;> ring

variable (hu : U ⊆ B)

include hu

/-- **Half coefficient for a separator inside the buffer.**
The estimate holds at all temperatures without commutativity. -/
theorem mixedCMI_gibbsState_le_half_sum :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      β ^ 2 / 2 * ∑ x ∈ U, siteCoupling S w x ^ 2 := by
  let t (x : V) := |β| * siteCoupling S w x
  refine (hw.mixedCMI_gibbsState_le_bufferArea hH β hp ha hc hs (b := t)
    (fun _ _ ↦ le_rfl)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [ite_eq_left (hu hx)]
  have hn : 0 ≤ t x := mul_nonneg (abs_nonneg _) (siteCoupling_nonneg S w hw.nonneg x)
  refine (mul_le_mul_of_nonneg_left (Real.tanh_le_self
    (show 0 ≤ t x / 2 by positivity)) hn).trans_eq ?_
  unfold t
  rw [← mul_div_assoc, ← sq, mul_pow, sq_abs]
  ring

omit ha hc hs hu in
/-- If every coupling across the two ends is mediated by the buffer,
the whole buffer is an admissible separator. -/
theorem mixedCMI_gibbsState_le_buffer_sum
    (h : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C) :
    mixedCMI (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A B C ≤
      β ^ 2 / 2 * ∑ x ∈ B, siteCoupling S w x ^ 2 := by
  refine hw.mixedCMI_gibbsState_le_half_sum hH β hp (D := A) (Subset.refl _)
    (fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hp.disjoint_AC.symm hx)) ?_ (Subset.refl _)
  have he : Aᶜ \ B = C := by
    rw [← hp.union_eq_compl_left]
    exact union_sdiff_cancel_left hp.disjoint_BC
  simpa only [he, sdiff_union_self_eq_union] using h

end Interaction.IsCouplingWeight

end ManyBody
