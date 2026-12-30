/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.GraphDecay
public import QICLean.ManyBody.Sites.OnsiteSplitting

/-!
# Global Markov estimates independent of all one-site fields

The site budget below counts only couplings. There is no norm bound on
the fields and their sum need not commute with the couplings. In the
product case even the local dimensions are absent from the rate.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator Real

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset Ω} {Φ : Interaction X S} {w : ι → ℝ}
    {A B C : Finset Ω} {p : Ω → ℕ} {m : ℕ} {L b β : ℝ}

/-- A path certificate in the support graph using only coupling costs. -/
theorem Interaction.couplings_pathBound
    (hw : ∀ i, 1 < (S i).card → HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, w i * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y) :
    Interaction.PathBound Φ.couplings (fun i ↦ if 1 < (S i).card then w i else 0)
      A C (graphStepPotential (supportGraph S) A m 1) m L
        (innerBoundary (supportGraph S) A).card := by
  refine .of_supportGraph (fun i ↦ ?_) hL (fun x ↦ ?_) hd
  · rw [Interaction.couplings_term]
    split
    · exact hw i ‹_›
    · exact .zero
  · simpa only [filter_filter, sum_filter, ite_and, ite_mul, zero_mul] using hs x

/-- The arity bound converts an operator-norm budget on couplings
into a path budget. The one-site terms have zero weight. -/
theorem Interaction.arity_budget [∀ x, Nonempty (X x)] {k d : ℕ} {J : ℝ}
    (hk : ∀ i, 1 < (S i).card → (S i).card ≤ k)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J) :
    ∃ w : ι → ℝ, (∀ i, HasOnsiteCost (S i) (Φ.couplings.term i) (w i)) ∧
      ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ k * arityCost k d * J := by
  let w (i : ι) := if 1 < (S i).card then arityCost k d * ‖Φ.term i‖ else 0
  refine ⟨w, fun i ↦ ?_, fun x ↦ ?_⟩
  · rw [Interaction.couplings_term]
    unfold w
    split
    · exact (IsOnsiteFactor.arity (hk i ‹_›) fun x _ ↦ hdim x).estimate (Φ.mem i)
    · exact .zero
  · have ha := zero_lt_one.trans_le (one_le_arityCost k d)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) (by positivity :
      0 ≤ (k : ℝ) * arityCost k d))
    conv_rhs => rw [mul_sum, ← filter_filter, sum_filter]
    refine sum_le_sum fun i _ ↦ ?_
    unfold w
    split
    · have hc := hk i ‹_›
      rw [mul_comm (_ * ‖Φ.term i‖), ← mul_assoc]
      gcongr
    · simp

namespace GlobalMarkov

variable [∀ x, Nonempty (X x)] {ρ : Matrix (Config X) (Config X) ℂ}

/-- Both information bounds use the cheaper end of the support
graph and a budget independent of all one-site fields. -/
theorem mixedCMI_sub_relativeEntropy_couplings (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hw : ∀ i, 1 < (S i).card → HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, w i * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    Real.PathEstimate (mixedCMI ρ hρ.isHermitian A B C -
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)) (|β| * L)
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  rw [Nat.cast_min]
  exact mixedCMI_sub_relativeEntropy_couplingEstimate_min hpart hHerm
    (Interaction.couplings_pathBound hw hL hs hd)
    (Interaction.couplings_pathBound hw hL hs fun x hx y hy ↦ by
      rw [SimpleGraph.edist_comm]
      exact hd y hy x hx) β hρ hρ1

/-- Gibbs-state estimates for an arbitrary coupling profile. -/
theorem gibbsState_mixedCMI_couplings (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hw : ∀ i, 1 < (S i).card → HasOnsiteCost (S i) (Φ.term i) (w i))
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, w i * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L)
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hi := mixedCMI_sub_relativeEntropy_couplings hpart hHerm hw hL hs hd β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rwa [quantumRelativeEntropy_self, sub_zero] at hi

/-- **Dimension and field independent decay for product couplings.**
Only the nontrivial couplings need to be products. In particular
arbitrary one-site terms may be added to a sum of Pauli strings. -/
theorem gibbsState_mixedCMI_product_couplings (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℂ)
    (hu : ∀ i, 1 < (S i).card → ∃ u : Ω → Matrix (Config X) (Config X) ℂ,
      (∀ x, u x ∈ supportedOperators X {x}) ∧
      (∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ) ∧
      Φ.term i = c i • ((S i).toList.map u).prod)
    (hL : 0 ≤ L) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖c i‖ * (S i).card ≤ L)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * L)
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  refine gibbsState_mixedCMI_couplings hpart hHerm (w := fun i ↦ ‖c i‖) ?_ hL hs hd β
  intro i hi
  obtain ⟨u, hu, hv, he⟩ := hu i hi
  rw [he]
  simpa only [mul_one] using (HasOnsiteCost.atom (Z := S i) u hu hv).smul (c i)

variable {k d : ℕ} {J M : ℝ}

/-- Conversion from operator norm to an incident cost, with a
user-specified expansion factor `M` and arity `k`. -/
theorem gibbsState_mixedCMI_of_cost_factor (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hk : ∀ i, 1 < (S i).card → (S i).card ≤ k)
    (hM : 0 ≤ M) (hw : ∀ i, 1 < (S i).card → HasOnsiteCost (S i) (Φ.term i) (M * ‖Φ.term i‖))
    (hJ : 0 ≤ J) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C) (|β| * (k * M * J))
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  refine gibbsState_mixedCMI_couplings hpart hHerm hw (by positivity) (fun x ↦ ?_) hd β
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) (by positivity : 0 ≤ (k : ℝ) * M))
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_comm (M * _), ← mul_assoc]
  have := hk i (mem_filter.mp hi).2.2
  gcongr

/-- **Arbitrary k-body couplings** on a finite graph. The
dimension dependence is `min(d^k, (2d)^(k-1))` for positive `d`. -/
theorem gibbsState_mixedCMI_k_body (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hk : ∀ i, 1 < (S i).card → (S i).card ≤ k)
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    (hJ : 0 ≤ J) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C)
        (|β| * (k * arityCost k d * J))
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  exact gibbsState_mixedCMI_of_cost_factor hpart hHerm hk
    (zero_le_one.trans (one_le_arityCost k d)) (fun i hi ↦
      (IsOnsiteFactor.arity (hk i hi) fun x _ ↦ hdim x).estimate (Φ.mem i)) hJ hs hd β

/-- Two-site couplings with incident strength `J`. Each pair may
have one endpoint of arbitrarily large dimension. -/
theorem gibbsState_mixedCMI_two_body (hpart : IsTripartition A B C)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hk : ∀ i, 1 < (S i).card → (S i).card ≤ 2)
    (hdim : ∀ i, 1 < (S i).card → ∃ x ∈ S i, Fintype.card (X x) ≤ d)
    (hJ : 0 ≤ J) (hs : ∀ x, ∑ i with x ∈ S i ∧ 1 < (S i).card, ‖Φ.term i‖ ≤ J)
    (hd : ∀ x ∈ A, ∀ y ∈ C, (m : ℕ∞) ≤ (supportGraph S).edist x y)
    (β : ℝ) :
    Real.PathEstimate (mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C)
        (|β| * (4 * d * J))
        (min (innerBoundary (supportGraph S) A).card (innerBoundary (supportGraph S) C).card : ℕ)
        m := by
  rw [show (4 : ℝ) * d = (2 : ℕ) * (2 * (d : ℝ)) by push_cast; ring]
  refine gibbsState_mixedCMI_of_cost_factor hpart hHerm hk (by positivity) ?_ hJ hs hd β
  intro i hi
  obtain ⟨x, hx, hd'⟩ := hdim i hi
  have h1 : ((S i).erase x).card = 1 := by
    rw [card_erase_of_mem hx]
    have := hk i hi
    omega
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hxy : x ∉ ({y} : Finset Ω) := hy ▸ notMem_erase _ _
  have h : IsOnsiteFactor X (S i) (2 * d) := by
    have he : insert x ({y} : Finset Ω) = S i := by rw [← hy, insert_erase hx]
    have hc := (IsOnsiteFactor.singleton (X := X) y).insert_site hxy
    rw [he, mul_one] at hc
    exact hc.mono (Matrix.Grothendieck.testCost_le_two_mul hd')
  exact h.estimate (Φ.mem i)

end GlobalMarkov
end ManyBody
