/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.FieldDecay
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.Analysis.Real.PathPower

/-!
# Global Markov bounds on open boxes

Use ceiling distance in units of interaction range. We pay for a cut
only once and can choose the cheaper of the two cuts, measured by
edges or sites. The normalized power bound recovers the temperature
variable of the global Markov theorem.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.GlobalMarkov

open integerBoxGraph (crossingFactor)

variable {D d r : ℕ} {a b : Fin D → ℤ} {X : integerBox a b → Type*}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)} {Φ : Interaction X S}
    {A B C : Finset (integerBox a b)} {J L : ℝ} {w : ι → ℝ}

/-- A bound on the normalized cost of a cut, expressed using either
its undirected edges or the sites of its inner boundary. -/
noncomputable def boxCutCost (r : ℕ) (A : Finset (integerBox a b)) : ℝ :=
  min ((r : ℝ) * (edgeBoundary (integerBoxGraph a b) A).card)
    ((crossingFactor D r : ℝ) * (boxBoundary A).card)

theorem boxCutCost_nonneg (r : ℕ) (A : Finset (integerBox a b)) :
    0 ≤ boxCutCost r A := by unfold boxCutCost; positivity

/-- Interaction-step certificate with no dimension or arity parameter
when the cost of each term is known. -/
theorem boxPathBound (A C : Finset (integerBox a b)) (hr : 0 < r)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) (hL : 0 ≤ L)
    (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L) :
    Interaction.PathBound Φ w A C
      (graphStepPotential (integerBoxGraph a b) A (regionDist A C) r)
      (regionDist A C ⌈/⌉ r) L (boxCutCost r A) := by
  refine .of_graph hw hL (boxCutCost_nonneg _ _) hs ?_ hr
    (fun i x hx y hy ↦ by rw [integerBoxGraph.edist]; exact_mod_cast hdiam i x hx y hy)
    (fun x hx y hy ↦ by rw [integerBoxGraph.edist]; exact_mod_cast regionDist_le hx hy)
  have hn (i) : 0 ≤ w i * (S i).card := mul_nonneg (hw i).nonneg (by positivity)
  unfold boxCutCost
  rw [min_mul_of_nonneg _ _ hL]
  refine le_min ?_ ?_
  · exact (integerBoxGraph.sum_weight_crossing_le_edgeBoundary A S _ L r
      hn hL hdiam hs).trans_eq (by ring)
  · exact (integerBoxGraph.sum_weight_crossing_le_crossingFactor A S _ L r
      hn hL hdiam hs).trans_eq (by ring)

/-- The MED error for a fixed profile on an open box. -/
theorem medGap_box [∀ x, Nonempty (X x)]
    (hpart : IsTripartition A B C) (hr : 0 < r) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) (hL : 0 ≤ L)
    (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L) (β : ℝ) :
    Real.PathEstimate (medGap hpart β Φ) (|β| * L) (boxCutCost r A) (regionDist A C ⌈/⌉ r) :=
  medGap_pathEstimate hpart hHerm (boxPathBound A C hr hdiam hw hL hs) β

/-- Box estimate for an arbitrary state, with the smaller of both
edge and site bounds on both cuts. -/
theorem mixedCMI_sub_relativeEntropy_box [∀ x, Nonempty (X x)]
    (hpart : IsTripartition A B C) (hr : 0 < r) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) (hL : 0 ≤ L)
    (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L)
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  have h := boxPathBound C A hr hdiam hw hL hs
  rw [regionDist_comm] at h
  exact mixedCMI_sub_relativeEntropy_pathEstimate_min hpart hHerm
    (boxPathBound A C hr hdiam hw hL hs) h β hρ hρ1

/-- Gibbs-state bound at every signed inverse temperature. -/
theorem gibbsState_mixedCMI_box [∀ x, Nonempty (X x)]
    (hpart : IsTripartition A B C) (hr : 0 < r) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (hw : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) (hL : 0 ≤ L)
    (hs : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L) (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L)
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hi := mixedCMI_sub_relativeEntropy_box hpart hr hHerm hdiam hw hL hs β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

/-- The universal factor for passing from local operator norms to
incident cost, using the better of the trace-orthogonal and the
successive bipartite expansions. -/
noncomputable def boxCostFactor (D d r : ℕ) : ℝ :=
  (localBallCard D r : ℝ) * arityCost (localBallCard D r) d

theorem one_le_boxCostFactor (D d r : ℕ) : 1 ≤ boxCostFactor D d r :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast one_le_localBallCard D r)
    (one_le_arityCost _ _)

theorem IsLocalHamiltonian.exists_profile [∀ x, Nonempty (X x)]
    (h : IsLocalHamiltonian r J Φ) (hdim : ∀ x, Fintype.card (X x) ≤ d) :
    ∃ w : ι → ℝ, (∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)) ∧
      ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ boxCostFactor D d r * J := by
  let k := localBallCard D r
  let M := arityCost k d
  have hm := zero_lt_one.trans_le (one_le_arityCost k d)
  have har (i : ι) : (S i).card ≤ k := card_subset_le_diameterBound_of_diam_le (h.diam_le i)
  refine ⟨fun i ↦ M * ‖Φ.term i‖, fun i ↦
    (IsOnsiteFactor.arity (har i) fun x _ ↦ hdim x).estimate (Φ.mem i), fun x ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.budget_le x)
    (zero_le_one.trans (one_le_boxCostFactor D d r)))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change M * ‖Φ.term i‖ * (S i).card ≤ k * M * ‖Φ.term i‖
  rw [mul_comm (_ * ‖Φ.term i‖), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (har i)) hm.le) (norm_nonneg _)

variable [∀ x, Nonempty (X x)]

/-- The norm-budget version of the MED estimate. -/
theorem IsLocalHamiltonian.medGap_path (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ) :
    Real.PathEstimate (medGap hpart β Φ) (boxCostFactor D d r * (|β| * J))
      (boxCutCost r A) (regionDist A C ⌈/⌉ r) := by
  obtain ⟨w, hw, hs⟩ := h.exists_profile hdim
  rw [mul_left_comm (boxCostFactor D d r)]
  exact medGap_box hpart hr h.hermitian h.diam_le hw
    (mul_nonneg (zero_le_one.trans (one_le_boxCostFactor D d r)) hJ) hs β

/-- Global Markov bound in terms of the norm budget alone. -/
theorem IsLocalHamiltonian.excess_path (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (boxCostFactor D d r * (|β| * J))
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  obtain ⟨w, hw, hs⟩ := h.exists_profile hdim
  rw [mul_left_comm (boxCostFactor D d r)]
  exact mixedCMI_sub_relativeEntropy_box hpart hr h.hermitian h.diam_le hw
    (mul_nonneg (zero_le_one.trans (one_le_boxCostFactor D d r)) hJ) hs β hρ hρ1

/-- The norm-budget estimate at the Gibbs state itself. -/
theorem IsLocalHamiltonian.gibbs_path (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian h.hermitian)) A B C)
      (boxCostFactor D d r * (|β| * J))
        (min (boxCutCost r A) (boxCutCost r C)) (regionDist A C ⌈/⌉ r) := by
  have hH := Φ.isHermitian_hamiltonian h.hermitian
  have hi := h.excess_path hdim hpart hr hJ β (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

/-- Uniform decay rate in the normalized temperature variable.
The range is protected at zero for positivity of the constant. -/
noncomputable def pathMarkovRate (D d r : ℕ) : ℝ :=
  1 / (2 * (max r 1 : ℕ) * boxCostFactor D d r)

/-- Uniform prefactor in the inner-boundary formulation. -/
noncomputable def pathMarkovPrefactor (D d r : ℕ) : ℝ :=
  16 * boxCostFactor D d r * max 1 (crossingFactor D r : ℝ)

theorem pathMarkovRate_pos (D d r : ℕ) : 0 < pathMarkovRate D d r := by
  have hk := zero_lt_one.trans_le (one_le_boxCostFactor D d r)
  unfold pathMarkovRate
  positivity

theorem pathMarkovPrefactor_pos (D d r : ℕ) : 0 < pathMarkovPrefactor D d r := by
  have hk := zero_lt_one.trans_le (one_le_boxCostFactor D d r)
  unfold pathMarkovPrefactor
  positivity

/-- In all positive lattice dimensions nearest-neighbour couplings
have a normalized decay exponent proportional to `1/d`. -/
theorem pathMarkovRate_one (D d : ℕ) (hd : 2 ≤ d) :
    pathMarkovRate (D + 1) d 1 = 1 / (8 * d) := by
  simp [pathMarkovRate, boxCostFactor, localBallCard, arityCost_two d hd]
  ring

/-- The power in the local dimension is reduced from `r+1` to `r`
on a chain, for fixed range and growing dimension. -/
theorem pathMarkovRate_chain (d r : ℕ) (hd : 1 ≤ d) :
    pathMarkovRate 1 d r =
      1 / (2 * (max r 1 : ℕ) * ((r + 1 : ℝ) *
        min ((d : ℝ) ^ (r + 1)) ((2 * d : ℝ) ^ r))) := by
  simp only [pathMarkovRate, boxCostFactor, localBallCard, IntegerLattice.diameterBound_one_dim,
    arityCost, max_eq_right hd, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

private theorem path_le_normalized {z u y : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (h : Real.PathEstimate y (boxCostFactor D d r * u) z (regionDist A C ⌈/⌉ r))
    {n : ℕ} (hz : z ≤ (crossingFactor D r : ℝ) * n) :
    y ≤ pathMarkovPrefactor D d r * (1 + u) * n *
      (u / (1 + u)) ^ (pathMarkovRate D d r * (regionDist A C : ℝ)) := by
  have hk := one_le_boxCostFactor D d r
  have hk' := zero_lt_one.trans_le hk
  unfold pathMarkovRate pathMarkovPrefactor
  rw [max_eq_left (show 1 ≤ r from hr)]
  refine (h.rpow_distance hr hu hk).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hz' := hz.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg n))
  exact (mul_le_mul_of_nonneg_left hz' (by positivity :
    0 ≤ 16 * boxCostFactor D d r * (1 + u))).trans_eq (by ring)

/-- Uniform MED approximation with the improved rate. -/
theorem IsLocalHamiltonian.medGap_le_normalized (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ) :
    medGap hpart β Φ ≤ pathMarkovPrefactor D d r * (1 + |β| * J) * (boxBoundary A).card *
      (|β| * J / (1 + |β| * J)) ^ (pathMarkovRate D d r * (regionDist A C : ℝ)) :=
  path_le_normalized (by positivity) hr (h.medGap_path hdim hpart hr hJ β) (min_le_right _ _)

/-- Normalized Markov bound using the smaller inner boundary. -/
theorem IsLocalHamiltonian.mixedCMI_le_normalized (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤ quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
      pathMarkovPrefactor D d r * (1 + |β| * J) *
        (min (boxBoundary A).card (boxBoundary C).card : ℕ) *
        (|β| * J / (1 + |β| * J)) ^ (pathMarkovRate D d r * (regionDist A C : ℝ)) := by
  refine sub_le_iff_le_add'.mp (path_le_normalized (by positivity) hr
    (h.excess_path hdim hpart hr hJ β hρ hρ1) ?_)
  rw [Nat.cast_min, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact min_le_min (min_le_right _ _) (min_le_right _ _)

/-- Normalized Gibbs-state bound with no sign restriction. -/
theorem IsLocalHamiltonian.gibbsCMI_le_normalized (h : IsLocalHamiltonian r J Φ)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hpart : IsTripartition A B C) (hr : 0 < r) (hJ : 0 ≤ J) (β : ℝ) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian h.hermitian)) A B C ≤
      pathMarkovPrefactor D d r * (1 + |β| * J) *
        (min (boxBoundary A).card (boxBoundary C).card : ℕ) *
        (|β| * J / (1 + |β| * J)) ^ (pathMarkovRate D d r * (regionDist A C : ℝ)) := by
  have hH := Φ.isHermitian_hamiltonian h.hermitian
  have hi := h.mixedCMI_le_normalized hdim hpart hr hJ β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, zero_add] at hi

end ManyBody.GlobalMarkov
