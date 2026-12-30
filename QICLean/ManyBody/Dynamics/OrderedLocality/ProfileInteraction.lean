/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileBounds
public import QICLean.Analysis.Real.LocalityIntegral

/-!
# Interaction costs and paths

A potential increasing by at most one on each interaction support
certifies a lower bound on the number of interactions from A to C.
Costs may be specified separately even for interactions with identical
supports. Only the incident cost and the cost of crossing A are needed.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset Ω} {Φ : Interaction X S} {w : ι → ℝ}
    {A B C : Finset Ω} {p : Ω → ℕ} {m : ℕ} {L b β : ℝ}

/-- Cost of the terms with a prescribed support. -/
noncomputable def supportProfile (S : ι → Finset Ω) (w : ι → ℝ) (Z : Finset Ω) : ℝ :=
  ∑ i with S i = Z, w i

theorem sum_supportProfile_mul (S : ι → Finset Ω) (w : ι → ℝ)
    (q : Finset Ω → Prop) [DecidablePred q] (f : Finset Ω → ℝ) :
    ∑ Z with q Z, supportProfile S w Z * f Z = ∑ i with q (S i), w i * f (S i) := by
  unfold supportProfile
  simp_rw [sum_mul, sum_filter (s := (univ : Finset ι))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

namespace Interaction

/-- Geometric and analytic data for an indexed interaction.
Here `L` is a per-site budget, `b L` a cut budget, and `p` certifies a
separation of at least `m` interaction steps from `A` to `C`. -/
structure PathBound (Φ : Interaction X S) (w : ι → ℝ) (A C : Finset Ω) (p : Ω → ℕ)
    (m : ℕ) (L b : ℝ) : Prop where
  cost : ∀ i, HasOnsiteCost (S i) (Φ.term i) (w i)
  site_nonneg : 0 ≤ L
  cut_nonneg : 0 ≤ b
  site : ∀ x, ∑ i with x ∈ S i, w i * (S i).card ≤ L
  cut : ∑ i with (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A), w i * (S i).card ≤ b * L
  left : ∀ x ∈ A, p x = 0
  right : ∀ x ∈ C, m ≤ p x
  step : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, p x ≤ p y + 1

namespace PathBound

variable (h : PathBound Φ w A C p m L b)

include h

/-- The cost does not depend on the choice of sign of the Hamiltonian. -/
theorem neg : PathBound (-Φ) w A C p m L b :=
  { h with cost := fun i ↦ (h.cost i).neg }

/-- The potential is reversible. Only the budget at the other cut changes. -/
theorem swap {b' : ℝ} (hb' : 0 ≤ b')
    (hc : ∑ i with (∃ x ∈ S i, x ∈ C) ∧ (∃ y ∈ S i, y ∉ C),
      w i * (S i).card ≤ b' * L) :
    PathBound Φ w C A (fun x ↦ m - p x) m L b' where
  cost := h.cost
  site_nonneg := h.site_nonneg
  cut_nonneg := hb'
  site := h.site
  cut := hc
  left x hx := Nat.sub_eq_zero_of_le (h.right x hx)
  right x hx := by simp [h.left x hx]
  step i x hx y hy := by have := h.step i y hy x hx; omega

theorem toProfileBound : ProfileBound (supportProfile S w) A C p m L b where
  nonneg _ := sum_nonneg fun i _ ↦ (h.cost i).nonneg
  site_nonneg := h.site_nonneg
  cut_nonneg := h.cut_nonneg
  site x := by
    rw [sum_supportProfile_mul S w _ (fun Z ↦ Z.card)]
    exact h.site x
  cut := by
    rw [sum_supportProfile_mul S w _ (fun Z ↦ Z.card)]
    exact h.cut
  left := h.left
  right := h.right
  step Z hZ := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero hZ
    rw [← (mem_filter.mp hi).2]
    exact h.step i

theorem crossing_le :
    ∑ i with (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A), ‖Φ.term i‖ ≤ b * L / 2 := by
  refine (sum_le_sum fun i _ ↦ (h.cost i).norm_le).trans ?_
  have hc := sum_supportProfile_mul S w
    (fun Z ↦ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A)) (fun _ ↦ 1)
  simp only [mul_one] at hc
  rw [← hc]
  exact h.toProfileBound.sum_crossing_le

/-- At separation two or greater no term couples the two outer regions. -/
theorem split (hcover : A ∪ B ∪ C = univ) (hm : 2 ≤ m) (i : ι) :
    S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hn.1
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hn.2
  have hall (z : Ω) : z ∈ A ∨ z ∈ B ∨ z ∈ C := by
    have hz : z ∈ A ∪ B ∪ C := hcover.symm ▸ mem_univ z
    simpa [or_assoc] using hz
  simp only [mem_union] at hx' hy'
  have hc := h.right x (by specialize hall x; tauto)
  have ha := h.left y (by specialize hall y; tauto)
  have hs := h.step i x hx y hy
  omega

/-- Adding an arbitrary field costs nothing in the locality envelope. -/
theorem localityEnvelope_add_field [∀ x, Nonempty (X x)]
    (hcover : A ∪ B ∪ C = univ) (hd : Disjoint A (B ∪ C)) (hm : 2 ≤ m)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hβ : 0 ≤ β)
    {F : Matrix (Config X) (Config X) ℂ} (hF : IsOnsiteField F) :
    Real.LocalityEnvelope (fun t : ℝ ↦ Real.log (orderedNorm A B C
      (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • (F + Φ.hamiltonian))))) (β * L) b m := by
  let _ : SupportRange Ω := ⟨fun _ Z ↦ Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C⟩
  have hs : ∀ i, SupportRange.allowed 1 (S i) := h.split hcover hm
  have hlocal (x : Ω) : ∑ i with x ∈ S i, ‖Φ.term i‖ ≤ L := by
    refine (sum_le_sum fun i hi ↦ ?_).trans (h.site x)
    refine (h.cost i).norm_le.trans (le_mul_of_one_le_right (h.cost i).nonneg ?_)
    exact_mod_cast card_pos.mpr ⟨x, (mem_filter.mp hi).2⟩
  have hc : (LocalTermFamily.ofInteraction Φ hHerm hs hlocal).HasProfile
      (supportProfile S w) := by
    intro Z
    refine HasOnsiteCost.sum _ fun i hi ↦ ?_
    simpa only [(mem_filter.mp hi).2] using h.cost i
  have hp (E : ℝ) (hE : 1 ≤ E) (t : ℝ) :=
    h.toProfileBound.log_exp_add_field_le hcover hd (fun _ hz ↦ hz) h.site_nonneg hβ hE hc hF t
  simp only [LocalTermFamily.totalHam_ofInteraction, show ∀ E : ℝ,
    2 * β * E * L = 2 * (β * L) * E from fun E ↦ by ring] at hp
  exact ⟨mul_nonneg hβ h.site_nonneg, h.cut_nonneg,
    fun t ↦ (hp 1 le_rfl t).trans (min_le_left _ _),
    fun E hE t ↦ (hp E hE t).trans (min_le_right _ _)⟩

/-- Uniform ordered-norm estimates for the Hamiltonian of a finite
hypergraph interaction, with no assumption on volume growth. -/
theorem localityEnvelope [∀ x, Nonempty (X x)]
    (hcover : A ∪ B ∪ C = univ) (hd : Disjoint A (B ∪ C)) (hm : 2 ≤ m)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hβ : 0 ≤ β) :
    Real.LocalityEnvelope (fun t : ℝ ↦ Real.log (orderedNorm A B C
      (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian)))) (β * L) b m := by
  simpa only [zero_add] using
    h.localityEnvelope_add_field hcover hd hm hHerm hβ IsOnsiteField.zero

/-- Ignoring one-site terms can only reduce costs. -/
theorem couplings : PathBound Φ.couplings w A C p m L b :=
  { h with
    cost := fun i ↦ by
      rw [couplings_term]
      split
      · exact h.cost i
      · exact HasOnsiteCost.zero.mono (h.cost i).nonneg }

end PathBound

omit [Fintype ι] in
theorem couplings_neg (Φ : Interaction X S) : (-Φ).couplings = -Φ.couplings := by
  apply LocalInteraction.ext
  funext i
  simp only [couplings_term, LocalInteraction.neg_term]
  split <;> simp

/-- The actual cost across a cut is controlled by just the couplings. -/
theorem crossing_le_of_couplings (h : PathBound Φ.couplings w A C p m L b) :
    ∑ i with (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A), ‖Φ.term i‖ ≤ b * L / 2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) h.crossing_le
  obtain ⟨⟨x, hx, ha⟩, ⟨y, hy, hc⟩⟩ := (mem_filter.mp hi).2
  have hxy : x ≠ y := fun he ↦ hc (he ▸ ha)
  rw [couplings_term, ite_eq_left (one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)]

/-- The strength of every one-site term can be omitted from the
incident budget for the original Hamiltonian. -/
theorem localityEnvelope_of_couplings [∀ x, Nonempty (X x)]
    (h : PathBound Φ.couplings w A C p m L b)
    (hcover : A ∪ B ∪ C = univ) (hd : Disjoint A (B ∪ C)) (hm : 2 ≤ m)
    (hHerm : ∀ i, (Φ.term i).IsHermitian) (hβ : 0 ≤ β) :
    Real.LocalityEnvelope (fun t : ℝ ↦ Real.log (orderedNorm A B C
      (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian)))) (β * L) b m := by
  simpa only [sub_add_cancel] using h.localityEnvelope_add_field hcover hd hm
    (couplings_hermitian hHerm) hβ (sub_couplings_isOnsiteField hHerm)

end Interaction
end ManyBody
