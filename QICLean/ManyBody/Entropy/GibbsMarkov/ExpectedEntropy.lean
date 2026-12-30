/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Sites.RegionProjection
public import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Entropy.VonNeumann.EntropySubadditivity
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Conditional information on a common matrix algebra

The normalized expectation on a region tensors the marginal with
maximally mixed noise outside. The added log dimensions cancel under
inclusion-exclusion. All four entropy terms can therefore be computed
on the full system, even before normalizing a Gibbs weight.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D E S : Finset V} {H K : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {A B C : Finset V} {ρ : Matrix (Config X) (Config X) ℂ}

/-- Overlap of the two large regions in a tripartition. -/
theorem IsTripartition.inter (hp : IsTripartition A B C) :
    (A ∪ B) ∩ (B ∪ C) = B := by
  have h := Finset.disjoint_left.mp hp.disjoint_AC
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hl, hr⟩ ↦ hl.elim (fun ha ↦ hr.resolve_right (h ha)) id,
    fun hb ↦ ⟨Or.inr hb, Or.inl hb⟩⟩

/-- Alternating entropy of conditional expectations on two regions. -/
noncomputable def entropyDifference (D E : Finset V) (M : Op) (hM : M.IsHermitian) : ℝ :=
  vonNeumannEntropy (regionExpectation D M) (isHermitian_regionExpectation hM) +
  vonNeumannEntropy (regionExpectation E M) (isHermitian_regionExpectation hM) -
  vonNeumannEntropy (regionExpectation (D ∩ E) M) (isHermitian_regionExpectation hM) -
  vonNeumannEntropy M hM

/-- All normalization logarithms cancel. -/
theorem entropyDifference_real_smul (D E : Finset V) (hH : H.IsHermitian) (t : ℝ) :
    entropyDifference D E (t • H) (hH.smul (IsSelfAdjoint.all t)) =
      t * entropyDifference D E H hH := by
  have he (S : Finset V) :
      vonNeumannEntropy (regionExpectation S (t • H))
        (isHermitian_regionExpectation (hH.smul (IsSelfAdjoint.all t))) =
      t * vonNeumannEntropy (regionExpectation S H) (isHermitian_regionExpectation hH) +
      Real.negMulLog t * H.trace.re := by
    have hh := isHermitian_regionExpectation (D := S) hH
    rw [vonNeumannEntropy_congr (regionExpectation_real_smul t H) _
      (hh.smul (IsSelfAdjoint.all t)), vonNeumannEntropy_real_smul t hh,
      trace_regionExpectation]
  rw [entropyDifference, he, he, he, vonNeumannEntropy_real_smul t hH, entropyDifference]
  ring

variable [∀ v, Nonempty (X v)]

/-- The expectation adds the log dimension of the discarded sites. -/
theorem vonNeumannEntropy_regionExpectation (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (D : Finset V) :
    vonNeumannEntropy (regionExpectation D ρ) (isHermitian_regionExpectation hρ.isHermitian) =
      regionEntropyOf ρ hρ.isHermitian D + Real.log (Fintype.card (ComplConfig X D)) := by
  let d := Fintype.card (RegionConfig X Dᶜ)
  have hd : 0 < d := Fintype.card_pos
  let τ := (d : ℂ)⁻¹ • (1 : Matrix (RegionConfig X Dᶜ) (RegionConfig X Dᶜ) ℂ)
  have hp : τ.PosSemidef := PosSemidef.one.smul (by positivity)
  have hu : τ.trace = 1 := by
    unfold τ
    rw [trace_smul, trace_one, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)
  have hd' : Fintype.card (ComplConfig X D) = d := Fintype.card_congr (complementEquiv X D)
  have he : regionExpectation D ρ = place D (regionMatrix ρ D) * place Dᶜ τ := by
    unfold τ
    rw [place_smul, place_one, Matrix.mul_smul, Matrix.mul_one, regionExpectation, hd']
    rfl
  have ha := regionMatrix_posSemidef X hρ D
  rw [vonNeumannEntropy_congr he _
    (posSemidef_place_mul_place disjoint_compl_right (Finset.union_compl D) ha hp).isHermitian,
    vonNeumannEntropy_place_mul_place disjoint_compl_right (Finset.union_compl D)
      ha hp ((trace_regionMatrix X ρ D).trans ht) hu,
    vonNeumannEntropy_inv_card_smul_one d rfl hd hp.isHermitian, hd']
  rfl

omit [∀ v, DecidableEq (X v)] in
/-- Complement log dimensions add across a tripartition. -/
theorem log_compl_add (hp : IsTripartition A B C) :
    Real.log (Fintype.card (ComplConfig X (A ∪ B))) +
      Real.log (Fintype.card (ComplConfig X (B ∪ C))) =
      Real.log (Fintype.card (ComplConfig X B)) := by
  have hd : Disjoint (A ∪ B)ᶜ (B ∪ C)ᶜ := by
    refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    have hh : x ∈ A ∪ B ∪ C := hp.union_eq_univ.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_compl, Finset.mem_union] at hx hx' hh
    tauto
  rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, card_complConfig,
    card_complConfig, card_complConfig, ← Finset.prod_union hd, ← compl_inf, hp.inter]

/-- Conditional information is the alternating entropy on a common algebra. -/
theorem mixedCMI_eq_entropyDifference (hp : IsTripartition A B C)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C = entropyDifference (A ∪ B) (B ∪ C) ρ hρ.isHermitian := by
  rw [entropyDifference, vonNeumannEntropy_regionExpectation hρ ht,
    vonNeumannEntropy_regionExpectation hρ ht, vonNeumannEntropy_regionExpectation hρ ht,
    hp.inter, mixedCMI, ← log_compl_add (X := X) hp]
  ring

/-- Compute the Gibbs conditional mutual information using the unnormalized
exponential, with only one division by its partition function. -/
theorem gibbsState_mixedCMI_eq_entropyDifference (hp : IsTripartition A B C)
    (hH : H.IsHermitian) (β : ℝ) :
    mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH) A B C =
      entropyDifference (A ∪ B) (B ∪ C) (exp ((-β) • H))
        (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.isHermitian /
      (exp ((-β) • H)).trace.re := by
  rw [mixedCMI_eq_entropyDifference hp (gibbsState_posSemidef β hH) (gibbsState_trace β hH)]
  exact (entropyDifference_real_smul _ _
    (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.isHermitian _).trans (inv_mul_eq_div _ _)

end ManyBody.GlobalMarkov
