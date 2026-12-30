/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ProfileDecay
public import QICLean.ManyBody.Entropy.GibbsMarkov.RegionEntropy
public import QICLean.ManyBody.Dynamics.OrderedLocality.GraphPath

/-!
# Global Markov bounds in graph distance

Using the support graph automatically accounts for missing interactions,
including a complete absence of paths. In that case the relaxation is
exact and conditional mutual information vanishes identically.
-/

@[expose] public section

open Finset
open scoped Real ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.GlobalMarkov

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset Ω} {Φ : Interaction X S} {w : ι → ℝ}
    {A B C : Finset Ω} {p : Ω → ℕ} {m : ℕ} {L b β : ℝ}

/-- Choose the cheaper of two coupling certificates in opposite directions.
The fields may have any strength. -/
theorem mixedCMI_sub_relativeEntropy_couplingEstimate_min (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ.couplings w A C p m L b)
    {q : Ω → ℕ} {b' : ℝ} (h' : Interaction.PathBound Φ.couplings w C A q m L b')
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L) (min b b') m := by
  rcases le_total b b' with hb | hb
  · rw [min_eq_left hb]
    exact mixedCMI_sub_relativeEntropy_couplingEstimate hpart hHerm h β hρ hρ1
  rw [min_eq_right hb, mixedCMI_comm]
  exact mixedCMI_sub_relativeEntropy_couplingEstimate hpart.swap hHerm h' β hρ hρ1

/-- The cheaper end of a cut can be used with every estimate. -/
theorem mixedCMI_sub_relativeEntropy_pathEstimate_min (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (h : Interaction.PathBound Φ w A C p m L b)
    {q : Ω → ℕ} {b' : ℝ} (h' : Interaction.PathBound Φ w C A q m L b')
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L) (min b b') m :=
  mixedCMI_sub_relativeEntropy_couplingEstimate_min hpart hHerm h.couplings h'.couplings β hρ hρ1

/-- **Graph-distance decay** for arbitrary states, using only a
one-site budget. The prefactor counts sites on the smaller boundary. -/
theorem mixedCMI_sub_relativeEntropy_graph (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L)
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  rw [Nat.cast_min]
  exact mixedCMI_sub_relativeEntropy_pathEstimate_min hpart hHerm
    (Interaction.PathBound.of_supportGraph hw hL hs hd)
    (Interaction.PathBound.of_supportGraph hw hL hs fun x hx y hy ↦ by
      rw [SimpleGraph.edist_comm]
      exact hd y hy x hx) β hρ hρ1

/-- **Gibbs Markov bound in the support graph.** The number of
interaction steps is the full exponent at high temperature. -/
theorem gibbsState_mixedCMI_graph (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L)
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hi := mixedCMI_sub_relativeEntropy_graph hpart hHerm hw hL hs hd β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

/-- For a scalar multiple of a product of single-site unitaries,
the cost is just the norm of that scalar. There is no dimension factor. -/
theorem gibbsState_mixedCMI_product_terms (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℂ)
    (hu : ∀ i, ∃ u : Ω → Matrix (Config X) (Config X) ℂ,
      (∀ x, u x ∈ supportedOperators X {x}) ∧
      (∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ) ∧
      Φ.term i = c i • ((S i).toList.map u).prod)
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i, ‖c i‖ * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C ≤
      16 * ((min (innerBoundary (supportGraph S) A).card
        (innerBoundary (supportGraph S) C).card : ℕ) * (|β| * L)) *
          Real.pathDecay (π / 2) (|β| * L) ^ (m - 1) := by
  refine (gibbsState_mixedCMI_graph hpart hHerm (w := fun i ↦ ‖c i‖) ?_ hL hs hd β).half_pi
  intro i
  obtain ⟨u, hu, hv, he⟩ := hu i
  rw [he]
  simpa only [mul_one] using (HasOnsiteCost.atom (Z := S i) u hu hv).smul (c i)

private theorem exists_incident_budget (Φ : Interaction X S) :
    ∃ w : ι → ℝ, (∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L := by
  let w (i : ι) := (∏ v ∈ S i, (Fintype.card (X v) : ℝ)) * ‖Φ.term i‖
  have hw (i) : HasOnsiteCost (S i) (Φ.term i) (w i) := .of_supported (Φ.mem i)
  have hn (i) : 0 ≤ w i * (S i).card := mul_nonneg (hw i).nonneg (by positivity)
  exact ⟨w, hw, ∑ i, w i * (S i).card, sum_nonneg fun i _ ↦ hn i,
    fun _ ↦ sum_le_univ_sum_of_nonneg hn⟩

/-- **Exactness without a path.** A disconnected support graph
separating the end regions gives both zero conditional mutual
information and exact MED, including at negative inverse temperature. -/
theorem exact_of_not_reachable (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hd : ∀ x ∈ A, ∀ y ∈ C, ¬(supportGraph S).Reachable x y) (β : ℝ) :
    medGap hpart β Φ = 0 ∧ mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C = 0 := by
  obtain ⟨w, hw, L, hL, hs⟩ := exists_incident_budget Φ
  have hp (m : ℕ) := Interaction.PathBound.of_supportGraph (A := A) (C := C)
    (D := m) hw hL hs (fun x hx y hy ↦ by
      rw [SimpleGraph.edist_eq_top_of_not_reachable (hd x hx y hy)]
      exact le_top)
  have hzero := Real.PathEstimate.nonpos_of_forall fun m ↦ medGap_pathEstimate hpart hHerm (hp m) β
  have hcm := gibbsState_mixedCMI_le_medGap hpart hHerm
    ((hp 2).split hpart.union_eq_univ le_rfl) β
  have hn := mixedCMI_nonneg hpart (gibbsState_posSemidef β (Φ.isHermitian_hamiltonian hHerm))
  exact ⟨le_antisymm hzero (hn.trans hcm), le_antisymm (hcm.trans hzero) hn⟩

end ManyBody.GlobalMarkov
